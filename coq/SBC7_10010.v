(* SBC7_10010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_10010_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LC1LG_0RF1LE_1RC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_1RC1RG_0LF1RE_1LC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_0LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LC_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_---0RB_1RG1RC_0RF0LG_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0RB1LA_1RC0RG_0RF0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0RB1LA_1RC1RG_0RF0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0RB1LA_1RC1RG_0RF0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10010_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0RD_0RB1LA_1RC1RG_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10010_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LB0LE_1RG0RD_0RB---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RB0RE_1LG0LD_0LB---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_10010_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_0LC0RF_0RF1RC_1LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA1RD_0RC0LF_0LF1LC_1RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.
