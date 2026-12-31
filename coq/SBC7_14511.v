(* SBC7_14511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_01 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_02 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1LG_1LC0RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_03 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_04 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_05 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_0LF1RC_1LC0RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_1LF1LG_0RF0LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_09 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_1LF1LG_0RF0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_10 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE0LG_1LF1RC_0RF0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_11 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1RD_1LF0LG_0RF0LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14511_12 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0RD_0LE1LD_1LF---_1LG0RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14511_13 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LE0LD_1RC0RG_1RF1LC_0RA0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A B [0] [0] [1;0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14511_14 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RG1LA_---0RE_1LF0LA_0LG1LE_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LD_0LG1RA_---0LE_1RF0RA_0RG1RE_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
