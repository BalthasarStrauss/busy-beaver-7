(* SBC7_20094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20094_00 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LD_1RE0RA_0LF---_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20094_01 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LE_1LC0RB_1LF0RC_1LC0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20094_02 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LF_0RE0RB_0LF---_1LG0RC_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20094_03 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LG_0RE0RB_0LF---_1LC0LG_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20094_04 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0LG_1LE0RB_1LC0LF_1LE---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20094_05 : ~halts (TM_from_str "1RB1RC_0RC0RA_1RD0RG_1LE0RC_0LA1LF_0LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LA_1LD0LG_1RE0LC_0RA1RF_0RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20094_06 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE0LG_1LF0LC_1RC0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20094_07 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RA_1RE1LG_1LF0LC_1RC0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_20094_08 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0RB_0LE1RF_1LD0LA_1LA0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F B [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20094_09 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD0RB_1LE---_1RA1RF_1LG0LF_0LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20094_10 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0LA_1LA0RE_0RF0LC_1RA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20094_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE0LG_1RC0LF_1LD---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20094_12 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE0LG_1RC0LF_1LD---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20094_13 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RA_0LE0LG_1RC0LF_1LD---_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_20094_14 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RC_1LE1RB_1LA0LF_0LF0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.
