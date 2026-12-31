(* SBC7_15226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_1LE1RD_0LB1RA_0RD0LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD---_1LE1RD_0LB1RG_0RD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0LA_1LE1RB_0LB---_0RD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RA_1LE1RD_0LB1RC_0RD0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15226_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RA_1RE---_1LB0LE_0LG1RE_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15226_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RE_1LE1RB_0LB1RA_0RD1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15226_06 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RE_1LE1RB_0LB1RA_0RD1LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15226_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD0RE_1LE1RB_0LB1RA_0RD1LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_08 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RE_1LE1RB_0LB---_0RD1LG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RE_1LE1RB_0LB1RA_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15226_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RE_1LE1RB_0LB1RA_0RD1LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15226_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RG_0LE---_0LB0LA_1LB1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15226_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD---_0LA1RE_1RA1LB_1RD1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15226_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0LA_---1RE_1RA1LB_1RD1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
