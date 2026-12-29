(* SBC7_1574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RD0LC_1RE1LG_0RD1RF_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_01 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RD1LC_0RG1RE_0RF0RD_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_02 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RD1LC_0RG1RE_1RF0RD_1RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_03 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RD1LC_1LE1RE_0RF0RD_0RA0RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1574_04 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF1LD_0RE0LG_1LB1RF_1LE0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF1RD_0LE0RG_1RB1LF_1RE0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1574_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF1LD_0RE1LG_1LB1RF_0RD0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF1RD_0LE1RG_1RB1LF_0LD0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1574_06 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF1LD_0RE1LG_1LB1RF_1LE0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF1RD_0LE1RG_1RB1LF_1RE0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_1574_07 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RF1LD_0RE1LG_1RB1RF_0RD0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LF1RD_0LE1RG_1LB1LF_0LD0RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_1574_08 : ~halts (TM_from_str "1RB0LB_1LA0LC_1RG1LD_0RE0LE_1RB0LF_0RC---_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_1LG1RD_0LE0RE_1LB0RF_0LC---_0LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_09 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LD---_1LE0RE_1RF1LE_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1574_10 : ~halts (TM_from_str "1RB0LB_1LA0RC_0LD1RE_1LC---_1RF1LE_0RG1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1574_11 : ~halts (TM_from_str "1RB0LB_1LA0RC_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_1574_12 : ~halts (TM_from_str "1RB0LB_1LA0RC_1LD---_1LE0RF_1RF1LD_1LD1RG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1574_13 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD---_1LG0RE_1RF0LD_0RD1RC_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_1574_14 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RD---_1RA0RE_1LF0RC_0LG1LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
