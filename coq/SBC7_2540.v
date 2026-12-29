(* SBC7_2540.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2540) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2540_00 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LD0RC_0LE---_1RF1LG_0RG1LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RD0LC_0RE---_1LF1RG_0LG1RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_2540_01 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LE1RD_0RB0RG_0LA1LF_1LA---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RE1LD_0LB0LG_0RA1RF_1RA---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2540_02 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF0RD_1LE---_0LB0LB_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RF0LD_1RE---_0RB0RB_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2540_03 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF0RD_1LE---_0LB0LG_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RF0LD_1RE---_0RB0RG_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2540_04 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF0RD_1LE---_0LB1LC_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RF0LD_1RE---_0RB1RC_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2540_05 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF0RD_1LE---_0LB1RB_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RF0LD_1RE---_0RB1LB_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_2540_06 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_1LE---_0LB0LB_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1RF1LD_1RE---_0RB0RB_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2540_07 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_1RE0RB_0RC0LB_0LD1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2540_08 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LF1RD_1RE0RB_0RC1LD_0LD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2540_09 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RA1RD_1LE---_0RC0LF_1LB0LA_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1LA1LD_1RE---_0LC0RF_1RB0RA_0LA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2540_10 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0LA0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2540_11 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD0RB_0RE0LB_1LF1RC_0LA---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2540_12 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RD1RC_1LE0RA_1RF0LE_1LD0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2540_13 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RE1LD_1LB0RC_0RF0LA_0RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2540_14 : ~halts (TM_from_str "1RB0LD_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
