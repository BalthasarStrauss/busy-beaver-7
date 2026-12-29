(* SBC7_635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_635_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_635_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0RD_0LE1LD_0LB1LG_1RB1RA_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_635_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_0LE0LE_1LB1LA_1LE0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LF1RD_0RE0RE_1RB1RA_1RE0LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_635_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_0LE0LG_1LB1LA_1LE0RG_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LF1RD_0RE0RG_1RB1RA_1RE0LG_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_635_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1RD_1RE1LE_1RF0LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_635_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1RD_1RG1LE_1RF0LC_1LD0RA_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_635_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE---_0LF0LF_0LB0RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE---_0RF0RF_0RB0LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_635_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE---_0LF0LF_0LB1RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE---_0RF0RF_0RB1LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_635_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE---_1RE0LF_0LB1RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE---_1LE0RF_0RB1LD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_635_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_0LF0LF_0LB0LC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_0RF0RF_0RB0RC_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_635_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_0LF0LF_0LB0LC_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_0RF0RF_0RB0RC_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_635_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_0LF0LF_0LB0RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_0RF0RF_0RB0LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_635_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_0LF0LF_0LB0RD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_0RF0RF_0RB0LD_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_635_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_0LF0LF_0LB1RD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_0RF0RF_0RB1LD_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_635_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1RG_1RF0LD_1RB1LD_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
