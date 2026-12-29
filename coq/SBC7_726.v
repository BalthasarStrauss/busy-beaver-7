(* SBC7_726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_726_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0LG_1RA1LD_0RD1LF_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_0RE0RG_1LA1RD_0LD1RF_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_726_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0LG_1RA1LD_0RD1RA_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_0RE0RG_1LA1RD_0LD1LA_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_0LB0RE_1RG0RD_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LB_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LC_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LC_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LC_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LE_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LE_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG0LE_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG1RA_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG1RA_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG1RC_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_726_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1LC0RD_1RG1RC_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
