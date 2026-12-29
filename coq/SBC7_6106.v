(* SBC7_6106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6106_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1RF_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6106_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_1LE0RC_1RF0LE_1LD0RG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6106_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE0RF_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE0LF_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6106_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1LC_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1RC_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6106_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1LE_0RF0LB_1LB1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1RE_0LF0RB_1RB1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6106_05 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1LE_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1RE_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6106_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1LG_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1RG_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6106_07 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6106_08 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB1RG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB1LG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6106_09 : ~halts (TM_from_str "1RB0RF_0LC0LA_---1LD_1LE0LG_1RA0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_---1RD_1RE0RG_1LA0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6106_10 : ~halts (TM_from_str "1RB0RF_0LC0LA_---1LD_1LE0LG_1RF0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_---1RD_1RE0RG_1LF0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_6106_11 : ~halts (TM_from_str "1RB0RF_0LC0LA_---1LD_1RE1LG_1RF0RD_1RB0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_---1RD_1LE1RG_1LF0LD_1LB0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6106_12 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LD1LB_1LE1LE_1RA0LB_1RG0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_1RD1RB_1RE1RE_1LA0RB_1LG0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_6106_13 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_1LB---_0LF0RA_1RG0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_1RE1RD_1RB---_0RF0LA_1LG0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_6106_14 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LE1LD_1LB---_1LF0RG_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RA_1RE1RD_1RB---_1RF0LG_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
