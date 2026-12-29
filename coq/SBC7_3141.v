(* SBC7_3141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3141_00 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LA1RD_1LA0LB_0LF0RA_1LD---_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_0RA1LD_1RA0RB_0RF0LA_1RD---_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_01 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LA1RD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_02 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LD1RD_1RE0LF_1LD0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_03 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_04 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_05 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LE1RD_1RE0LF_1LD0RA_1LD0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_06 : ~halts (TM_from_str "1RB0LE_0LC0RG_0LF1RD_1RE0LF_1LD0RA_1LD0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3141_07 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RA1RD_0RE---_0LF0RC_1LG0RD_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_08 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RA1RD_1RE0LA_1LF0RA_1RE1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_09 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RA1RD_1RE0LF_1LD0RA_1LD1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_10 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RA1RD_1RE0LF_1LF0RA_1RE1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3141_11 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RD1LB_1LE1RC_0LF---_1RC1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LG_0LD1RB_1RE1LC_0RF---_1LC1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3141_12 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RD1RD_1RE0LF_1LD0RA_1LD1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3141_13 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RE0RD_1RC1RA_1LF0RA_1LA0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3141_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_0RE0RD_1RC1RA_1LF0RA_1LA1LC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
