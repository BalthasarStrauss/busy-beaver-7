(* SBC7_942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_942_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LF_0RE1RA_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_942_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LF_0RE1RC_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_942_02 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LF_0RE1RF_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_942_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1LG_0RE0LD_1LF1RA_0LC0RG_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_942_04 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RE_0RE0RE_1LF1RA_0LC0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_942_05 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RF_0LE1RA_1LB1LF_0LG0LE_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LF_0RE1LA_1RB1RF_0RG0RE_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_942_06 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RF_0LE1RA_1RB1LE_0RC0RG_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_942_07 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0LC0LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_08 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0LC0LD_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_09 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_10 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_11 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_13 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_942_14 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_0RA0LD_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
