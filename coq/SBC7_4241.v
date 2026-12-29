(* SBC7_4241.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4241) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_00 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1LG_1LA0RA_1LA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_01 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1LG_1LA0RA_1LA1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_02 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1LG_1LC0RA_1LA1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LG_1RE---_1LA0RA_1LA0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LG_1RE---_1LA0RA_1LA1LG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RD_1RE---_1LA0RA_1LA0LG_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RD_1RE---_1LA0RA_1LA1LG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4241_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RD_1RE1LG_1LA0RA_1LA1RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4241_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD1RG_1LE0RB_0LA1RF_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4241_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB0RE_1LB0RG_1RC0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4241_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB0RE_1LB0RG_1RE0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_4241_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB0RE_1LF0RG_1RC0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_4241_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB1RE_1LA---_1RG0LC_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_4241_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB1RE_1LA0RG_1RC0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_4241_14 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB1LA_0RB1RE_1LA1RG_1RC0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
