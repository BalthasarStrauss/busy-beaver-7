(* SBC7_20377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20377_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LB0LD_0LB---_1LF0LD_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20377_01 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0LB_1RE---_1LF0LC_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20377_02 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RF_1LE---_0LA0RB_0RE1LA_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20377_03 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD0LE_0LC1RA_1LC1RF_1LC0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20377_04 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_0RE0LB_1LF0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20377_05 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_0RE0RB_1LF0LB_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20377_06 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_1RE0LB_1LE0RB_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20377_07 : ~halts (TM_from_str "1RB1RG_0RC1LF_0LD1RA_1RE0RB_1LD0LB_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20377_08 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD1LC_1RE0RB_0RA0LB_0LD0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_20377_09 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0RA_0LE---_1LF0LD_1RG1LC_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD0LA_0RE---_1RF0RD_1LG1RC_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20377_10 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RA_0RE0LE_0RC1LF_0LA---_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20377_11 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RB_0LE0LG_1LF1LC_0LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD1LB_0RE0RG_1RF1RC_0RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20377_12 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LC_0LE0RA_1LF0LE_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RC_0RE0LA_1RF0RE_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20377_13 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LC_0LE0RA_1LF0LE_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RC_0RE0LA_1RF0RE_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20377_14 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LF_0LE0RA_1LF0LE_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RF_0RE0LA_1RF0RE_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
