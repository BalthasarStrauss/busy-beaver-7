(* SBC7_15656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_15656_00 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0RG_1LE1RA_0LA1RF_---0RD_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [1] [0] [0;1] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LC0LD_0RE1LD_---0LF_1RG0RG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LC0LD_1RE1LD_---1RA_1RB1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15656_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_0LG0RA_0RE0LB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15656_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_0LG0RA_0RE0LB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15656_05 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD---_1RE1LD_1RB0RA_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_15656_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LB_1LE1LD_0LF0LG_1RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD0RB_1RE1RD_0RF0RG_1LB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LD_1RE1LD_---1RA_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_08 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LD_1RE1LD_0LE1RA_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LD_1RE1LD_1RB1RA_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15656_10 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LE_1LA1RE_0RC0RA_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15656_11 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0LG_1LA0LE_0RC0RF_1RE0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_0RD0RG_1RA0RE_0LC0LF_1LE0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15656_12 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RA_1RA1LE_1RC1LE_0RC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15656_13 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RA_1RE1LD_---1RA_1RG0RG_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15656_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RE_1RE1LD_1RG0RA_1RA0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
