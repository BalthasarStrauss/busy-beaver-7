(* SBC7_3712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3712_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3712_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LE_1LA1RD_0LD1RF_0RA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3712_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LF_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3712_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LF_1RE1RC_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3712_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_0LE0RB_1LF1RE_0RE0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3712_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_0LE0RB_1LF1RE_0RE0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3712_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_0LE0RB_1LF1RE_0RE0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3712_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3712_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_0LE0RA_1LC1RE_---1LA_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3712_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_1LA0LF_1LC1RC_0RG1LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3712_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RG_0LE0RB_1LF1RE_0RE0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3712_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RG_1LE0RG_0LB0LF_1LA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LG_1RE0LG_0RB0RF_1RA1RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3712_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RG_1LE1RE_0LB0LF_1LA1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LG_1RE1LE_0RB0RF_1RA1RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3712_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LC0RD_1RE0RD_1LB1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3712_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD---_1RE0RD_1LF1RG_1RD1LA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
