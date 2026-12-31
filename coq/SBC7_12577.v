(* SBC7_12577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LE_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_12577_01 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LE_1RE0RA_1LF0RC_1LC0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD0RE_1LE0LA_1RF0LC_1RC0RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_03 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_04 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_05 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12577_06 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0LF_1RE1LD_0LC1RG_---1LC_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_07 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1LB_1LE0RE_0RA0LF_0LD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1LB_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1LB_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12577_10 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1LF_1LE0RE_0RA0LC_0LD1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_11 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RB_1LE0RE_0RA0LF_0LD0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_12 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RB_1LE0RE_0RA0LF_0LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_13 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RD_1LE0RE_0RA0LF_0LD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_12577_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RD_1LE0RE_0RA0LF_0LD0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.
