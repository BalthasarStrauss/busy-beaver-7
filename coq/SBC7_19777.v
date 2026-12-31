(* SBC7_19777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19777_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_---0RD_1RA1RE_0LF0RD_1LG0LF_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_---0LD_1LA1LE_0RF0LD_1RG0RF_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19777_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LA1LD_1RA1LF_0LC0RD_1LA---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RA1RD_1LA1RF_0RC0LD_1RA---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19777_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LE0RD_0RF0LB_1RD1LC_1RA1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19777_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_0RE---_0LC0RA_1LA0LC_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_0LE---_0RC0LA_1RA0RC_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19777_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_1LE---_0LB0LF_1LA0LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_1RE---_0RB0RF_1RA0RA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19777_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_1LE0LA_0LB0LD_1RE---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_1RE0RA_0RB0RD_1LE---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19777_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF1LD_1LE0LA_0LB0LD_1RE---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF1RD_1RE0RA_0RB0RD_1LE---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19777_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RA0LD_0LE---_1LF1RG_1RA0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19777_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RA0LD_0RB---_1RF1LD_0LE0LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0LA0RD_0LB---_1LF1RD_0RE0RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19777_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RE0LD_1LE0RA_0LF1RC_1LA0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_0LE0RD_1RE0LA_0RF1LC_1RA0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19777_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1LD_1RA---_0LF0RF_0LA1LC_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1RD_1LA---_0RF0LF_0RA1RC_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19777_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1LD_1RA---_0LF0RF_1LB1LC_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1RD_1LA---_0RF0LF_1RB1RC_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19777_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LA1RD_---0RB_1LF0RG_0LA0LC_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RA1LD_---0LB_1RF0LG_0RA0RC_0RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19777_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RA0LC_---1RF_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19777_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LD0LC_1RA0LC_---1RF_0LD0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
