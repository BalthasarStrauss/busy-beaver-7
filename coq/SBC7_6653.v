(* SBC7_6653.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6653) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_6653_00 : ~halts (TM_from_str "1RB0RG_1LC---_1LD0RD_1RA1LE_0LF1RG_1LD1LF_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD0LD_1LA1RE_0RF1LG_1RD1RF_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6653_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_0LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6653_02 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_0LG0RF_1RA1RD_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_03 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_0RF0RF_1RA1RD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_04 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD0RF_1RA1RD_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_05 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD0RF_1RA1RD_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_06 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD0RF_1RA1RD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6653_07 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD0RF_1RA1RD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6653_08 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LD0RF_1RA1RD_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6653_09 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LG0RF_1RA1RD_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_10 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1LG0RF_1RA1RD_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6653_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1RF0RF_1RA1RD_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_12 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1RF0RF_1RA1RD_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1RF0RF_1RA1RD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6653_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1RF0RF_1RA1RD_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
