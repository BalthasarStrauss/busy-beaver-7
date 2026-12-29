(* SBC7_7167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7167_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LE_0LC0RD_0LF1LC_1RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7167_01 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LE_0LC1RD_0LF1LC_1RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7167_02 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0LE_0LD0LE_0LF1LC_1RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7167_03 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RB_0RE1LG_1RF---_0LD0LA_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7167_04 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RB_1RE1LG_0LF---_0LD0LA_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7167_05 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD0RB_1RE1LG_1LF---_0LD0LA_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7167_06 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7167_07 : ~halts (TM_from_str "1RB1LA_1RC1LC_0LD1RF_1RA0LE_---1LD_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7167_08 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD0RB_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD0LB_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7167_09 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD0RD_1LE1RB_0LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD0LD_1RE1LB_0RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7167_10 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD0RD_1LE1RB_0LF1LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD0LD_1RE1LB_0RF1RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7167_11 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD0RD_1LE1RB_1LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD0LD_1RE1LB_1RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_7167_12 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD0RE_0LF0LA_1RG0LC_0RE---_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_7167_13 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD0RE_1LF0LA_1RG0LC_1RE---_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_7167_14 : ~halts (TM_from_str "1RB1LA_1RC1LC_1LD0RE_1RF0LA_1RF0LC_1RC0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
