(* SBC7_13592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13592_00 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RE_1LB1LD_0RG1RF_1LA0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13592_01 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RE_1LB1LD_1RG1RF_0LA0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13592_02 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RE_1LB1LD_1RG1RF_1LA0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13592_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RG_1RF1RE_0RA1LE_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13592_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LF_1LA1LE_0RG1LD_0RD0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RF_1RA1RE_0LG1RD_0LD0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13592_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RF_0LA0LE_0RE1LD_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13592_06 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13592_07 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13592_08 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD0LE_1RE0RA_1LA0RC_1LG---_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;1] [1] [0;1;1;0] [1;1;1;0] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13592_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD---_0LB1LE_1LF0LC_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13592_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD---_0RD1LE_1LF0LC_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13592_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD0RG_0LE0LE_1LA1LF_1LD0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD0LG_0RE0RE_1RA1RF_1RD0LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=1 *)
Lemma sbc7_13592_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1RD_1LE1LA_1RF1LD_---0RB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13592_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1RE_1RA1LE_1LA1RF_0RA0RB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13592_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_0RD0LF_0LE---_1LA0RA_0RG1RF_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
