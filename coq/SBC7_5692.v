(* SBC7_5692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_5692_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RG_1LE1RD_1RF0LF_0LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5692_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RE_0LC0LE_0RF1LF_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5692_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LD_0RE0LD_1LF1RA_0LC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5692_03 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LA0LG_1LE0LD_1RF0LC_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5692_04 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD0RC_1RD0LE_1LF0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RA_1RD0LC_1LD0RE_1RF0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5692_05 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD0RE_1LB0LC_1RB0RF_1RE1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_5692_06 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_---1LC_0RG0LC_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_07 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_0RB0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_08 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_0RB0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_09 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_0RD0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_10 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_0RD0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_11 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_1RB0LC_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_12 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LF_1LE0RG_1RB0LF_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5692_13 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0RC_1LB0LE_1LF1RG_1LB0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5692_14 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD1LF_1LE0RG_---0LC_1LC1RE_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;0;1] [0;1] [0;1] 15000%N. Qed.
