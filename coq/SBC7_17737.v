(* SBC7_17737.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17737) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17737_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LG0RD_0LA1RE_1LA1LB_1LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1RG0LD_0RA1LE_1RA1RB_1RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17737_01 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA0LD_1LE---_1RA1RG_0LC1LG_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA0RD_1RE---_1LA1LG_0RC1RG_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17737_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RB_1LE0RE_0LF1LG_1RA0LE_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_---1LB_1RE0LE_0RF1RG_1LA0RE_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17737_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1RB_1RE0RA_1LA0LC_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_0RA1LB_1LE0LA_1RA0RC_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17737_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_1RE0RA_0RA0LC_1LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_1LE0LA_0LA0RC_1RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_17737_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_---1RE_1RG0LC_1RE1LB_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_---1LE_1LG0RC_1LE1RB_1LB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [1] [1] [0;1;1] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17737_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1LC0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1RC0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17737_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RA1RE_1RF0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_0LA1LE_1LF0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17737_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RC1LA_1LF---_1LD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LC1RA_1RF---_1RD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17737_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RB_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LB_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17737_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RA_0LC0LA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LA_0RC0RA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17737_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RE_0LC0LA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LE_0RC0RA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17737_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RF_0LC0LA_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LF_0RC0RA_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17737_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RF_0LC0LA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LF_0RC0RA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17737_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA0RF_1RB0LA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA0LF_1LB0RA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
