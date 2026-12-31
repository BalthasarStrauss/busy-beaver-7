(* SBC7_14022.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14022) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14022_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RA1LC_---1LF_1RF1RG_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_14022_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RA1LC_---1LF_1RG1RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RA1LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LA1RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RA1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LA1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RA1LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LA1RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RA1LG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LA1RG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RC1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LC1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14022_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RC1LG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LC1RG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14022_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14022_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RE0LD_0RE1RF_0LB0RA_0RG---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14022_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF0LD_0LE---_0RB1LG_1LA0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF0RD_0RE---_0LB1RG_1RA0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14022_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF0LD_0LE0LG_1RF1LB_0RB1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF0RD_0RE0RG_1LF1RB_0LB1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14022_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF0LD_0LE0LG_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF0RD_0RE0RG_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14022_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA0LD_1RB0RF_1RG1LA_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---0RD_1RA0RD_1LB0LF_1LG1RA_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14022_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA0LF_1LD1RF_1RG0RA_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_---0RD_1RA0RF_1RD1LF_1LG0LA_1LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
