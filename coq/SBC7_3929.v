(* SBC7_3929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3929_00 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF0LB_0LB1RD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF0RB_0RB1LD_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3929_01 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF0LB_0LB1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF0RB_0RB1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3929_02 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF0LB_0LB1RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF0RB_0RB1LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3929_03 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF1RD_0LB1RD_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF1LD_0RB1LD_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3929_04 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF1RD_0LB1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF1LD_0RB1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3929_05 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1RB_0RE---_1LF1RD_0LB1RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RG_1LD1LB_0LE---_1RF1LD_0RB1LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3929_06 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD1RG_1RE0LD_1LA0RB_1RB0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_3929_07 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1LC1RE_0LA---_1LE1LC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_3929_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1RE0LC_0LA---_1LE1LC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_3929_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0RG_1RE1RE_0LA---_1LE1LC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_3929_10 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD1RF_1LD1RE_---0LA_1LG0LC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_3929_11 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD0RD_0LE0RB_1RC0LF_1LG1LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3929_12 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0LE_1RE0RG_1LF0RC_1RE1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_3929_13 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RE_1LE1LE_1RA0RA_1LG1LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3929_14 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.
