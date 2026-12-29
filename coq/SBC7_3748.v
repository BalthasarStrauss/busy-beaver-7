(* SBC7_3748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_3748_00 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_1LA1LE_0LF0LD_1LC0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_0RD1LG_1RA1RE_0RF0RD_1RC0LB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3748_01 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_1RA1LD_0RB0RF_1LC0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3748_02 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_1RA1LD_0RB0RF_1LC0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3748_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_1RA1LD_0RB0RF_1LC0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3748_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD1RG_1RA1LD_0RB0RF_1LG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_3748_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_0LE0RA_0LF---_1LG1RF_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3748_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_0LE0RA_1LF1RG_0LA0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_3748_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_0LE1RA_1LA0LF_1LG0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3748_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RG_1LA0RB_1RD0LF_1LE0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_3748_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RG_1LA0RB_1RD0LF_1LE0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_3748_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1RB_1LA0RG_1LB0LF_1LD1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_3748_11 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD1RB_1RE0RG_1LB0LF_1LD1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3748_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RA_1LB1LE_1RG0RF_---0LC_1LE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_3748_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RF_---0LA_1RF1LA_1RG1LD_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3748_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LA0RC_1LD0LF_1LG0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RA0LC_1RD0RF_1RG0LA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.
