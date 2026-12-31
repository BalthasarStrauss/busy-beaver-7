(* SBC7_13297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13297_00 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1LE_1LE0RG_0LF0RC_0LA---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1LE_1LE1RB_0LF0RC_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_02 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1LE_1LE1RB_1LG0LF_0LA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_03 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD1RG_0LE---_1RA1LF_0LA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13297_04 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0LF_1RC1RE_1LF---_0LA0RB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_05 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0RE_1RE0RA_1RF0LE_1LA0LD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_06 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_07 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD1RA_0RE0RB_1LF0RG_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_08 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD1RA_1RE0RF_1LF0LD_0RB0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13297_09 : ~halts (TM_from_str "1RB0LB_0RC1RG_0RD0RG_1RE0LF_0LD---_1LG0RC_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_13297_10 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LC_0LE0RA_1LA0LF_0RD---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LG_1RD0RC_0RE0LA_1RA0RF_0LD---_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_11 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LD_0RE0RB_1RA1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13297_12 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0LE_0RC0RB_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13297_13 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD0RB_1LE0LA_1RF1RD_---1LD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13297_14 : ~halts (TM_from_str "1RB0LB_0RC1RG_1LD1LE_0LA---_0RE1RF_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
