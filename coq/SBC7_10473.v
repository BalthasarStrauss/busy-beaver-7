(* SBC7_10473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_10473_00 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0LF_1LE1RE_0RA0LC_0RC1LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1111 d1=1110 d1a=- *)
Lemma sbc7_10473_01 : ~halts (TM_from_str "1RB1RA_0RC0RD_1LD0RF_1LE0RE_1RA0LF_1LG0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1] [1;1;1;0] [1;0;1;0] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10473_02 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD0LG_1RE---_1LF1LA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_10473_03 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD0LG_1RE---_1LF1LA_0RE0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10473_04 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10473_05 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD1LF_1RE0LG_1LF1LA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10473_06 : ~halts (TM_from_str "1RB1RA_0RC0RD_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10473_07 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0LG_0RE0LG_1RF---_0RG1LA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10473_08 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0LG_0RE1LB_1RF---_0RG1LA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10473_09 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD1RF_1LE0LB_0RA0LF_0RG1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10473_10 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD1RF_1LE0LD_0RA0LF_0RG1LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10473_11 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD1RF_1LE0LD_0RA0LF_1RG1LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10473_12 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LB1RD_1LB---_0RA0LF_0LG1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10473_13 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LB1RD_1RC---_0RA0LF_0LG1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10473_14 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0LB_0LA0LF_1LF1RB_1LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0RB_0RA0RF_1RF1LB_1RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
