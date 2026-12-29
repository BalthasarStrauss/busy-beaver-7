(* SBC7_190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_190_00 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_0RF1LA_1LG1LD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_0LF1RA_1RG1RD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_190_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LC0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RC0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_190_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LF0RD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RF0LD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_190_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LE_1LB0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RE_1RB0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_190_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_1RE0LA_0RF1LE_1RG0LD_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_1LE0RA_0LF1RE_1LG0RD_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_190_05 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_0RF0RE_1RG0LG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_190_06 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_0RF0RE_1RG0LG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_190_07 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_0RF0RE_1RG1RB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_190_08 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_0RF0RE_1RG1RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_190_09 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_1RF0RE_1RG1RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_190_10 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RE1LB_1RF0RE_1RG1RB_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_190_11 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LA_0LE1RG_0RF1LB_1RD1LC_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_190_12 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LC_1RE0RG_0RA0RF_1RG1RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD1RC_1LE0LG_0LA0LF_1LG1LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_190_13 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1RC_0RF0LE_1RF0LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_190_14 : ~halts (TM_from_str "1RB---_0LC0RD_1LF0LD_1RE0RE_1LB1RG_1RB0LC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.
