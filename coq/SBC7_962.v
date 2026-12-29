(* SBC7_962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_962_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RC0LE_1LC0LD_1RG1LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LF_1LC0RE_1RC0RD_1LG1RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_962_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RC0LE_1LC0LD_1RG1LB_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LF_1LC0RE_1RC0RD_1LG1RB_1LB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_962_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RC0LE_1LC0LD_1RG1LB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LF_1LC0RE_1RC0RD_1LG1RB_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_962_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RC0LE_1LC0LD_1RG1LB_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LF_1LC0RE_1RC0RD_1LG1RB_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_962_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RG1LE_0LC0LF_0RE0RD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_962_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LF1LE_1RD0LC_1RA1RA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_962_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LG0LE_1LD1RF_0RD---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_962_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LG0LE_1LD1RF_0RD0RA_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_0LA1LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_0LB1LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_0RB1LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1LE1LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_12 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1LG1LA_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_962_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1RB1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_962_14 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1RC0LE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
