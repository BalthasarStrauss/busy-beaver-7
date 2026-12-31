(* SBC7_16771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16771_00 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RB0LD_1LE0RE_1RA0LF_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LB0RD_1RE0LE_1LA0RF_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16771_01 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RB0LD_1LE0RE_1RA0LF_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LB0RD_1RE0LE_1LA0RF_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16771_02 : ~halts (TM_from_str "1RB1RC_1LB1LC_1RB0LD_1LE0RE_1RA0LF_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1RC_1LB0RD_1RE0LE_1LA0RF_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=110100 d1a=11 *)
Lemma sbc7_16771_03 : ~halts (TM_from_str "1RB1RC_1LB1RA_0RD0RG_1LC0LE_1LF0RA_0LA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16771_04 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0LD_---1LE_0LF1LB_1LC0RC_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16771_05 : ~halts (TM_from_str "1RB1RC_1LB1RC_0RG0RD_1LE---_0LF1RC_1LC1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16771_06 : ~halts (TM_from_str "1RB1RC_1LB1RC_1RF1LD_0RA0LE_0LC1LA_1RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16771_07 : ~halts (TM_from_str "1RB1RC_1LC---_0LD0RC_1LE0LD_1LF0LD_1RG1LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0RD0LC_1RE0RD_1RF0RD_1LG1RC_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16771_08 : ~halts (TM_from_str "1RB1RC_1LC---_0LD0RC_1LE0LD_1LF0RF_1RG1LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0RD0LC_1RE0RD_1RF0LF_1LG1RC_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16771_09 : ~halts (TM_from_str "1RB1RC_1LC---_0LD0RC_1LE0LE_1LF0LD_1RG1LC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_0RD0LC_1RE0RE_1RF0RD_1LG1RC_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16771_10 : ~halts (TM_from_str "1RB1RC_1LC---_0LF1RD_0LG0RE_1RC0RB_0RD0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16771_11 : ~halts (TM_from_str "1RB1RC_1LC---_0LF1RD_0LG0RE_1RC1RG_0RD0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16771_12 : ~halts (TM_from_str "1RB1RC_1LC---_0LG1RD_1LF1RE_0RF0RG_0LC0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16771_13 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0LD_1LC1LG_0LA0RF_1RA1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16771_14 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0LD_1LC1LG_0LA0RF_1RA1RC_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
