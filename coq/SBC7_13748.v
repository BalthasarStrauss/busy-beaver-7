(* SBC7_13748.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13748) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13748_00 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA1LF_1RE0RC_1RC0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13748_01 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD0RF_1LE1RB_0LB0RG_1LG---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13748_02 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RF_1LC0LE_1LA0LF_0RA1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13748_03 : ~halts (TM_from_str "1RB0LD_1RC0LC_0RD1RG_1LE0LF_0RD0RC_1LA0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13748_04 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RF_---1LE_1LC1LG_0LA1LG_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LF_---1RE_1RC1RG_0RA1RG_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13748_05 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA1RF_1RD1RE_1LB---_0RB0RG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C C F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13748_06 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LB1RD_0LE0RF_1LG1LF_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RB1LD_0RE0LF_1RG1RF_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13748_07 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LB1RD_0LE0RF_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RB1LD_0RE0LF_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13748_08 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LB1RD_0LE1RB_1LG1LF_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RB1LD_0RE1LB_1RG1RF_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13748_09 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LB1RD_0LE1RG_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RB1LD_0RE1LG_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13748_10 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LD0RA_0RA1LE_1LF1RA_0LC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RD0LA_0LA1RE_1RF1LA_0RC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13748_11 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1RE_1LB1RD_1RF0RG_0RB0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13748_12 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1RE_1LB1RD_1RF1RG_0RB0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13748_13 : ~halts (TM_from_str "1RB0LD_1RC0LD_0RD0RF_1LE0RB_0LA0LD_1RG---_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13748_14 : ~halts (TM_from_str "1RB0LD_1RC0LD_0RD0RF_1LE0RB_0LA0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
