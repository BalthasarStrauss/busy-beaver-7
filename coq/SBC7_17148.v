(* SBC7_17148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17148_00 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RF1LD_1LE0LE_0RF1LG_0RA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LF1RD_1RE0RE_0LF1RG_0LA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17148_01 : ~halts (TM_from_str "1RB1RF_0LC1RC_0LC1LD_1LE0LE_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17148_02 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RG1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17148_03 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LE1LD_1LB1LG_1RF---_1LC0RA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1RE1RD_1RB1RG_1LF---_1RC0LA_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17148_04 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---1LG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17148_05 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0LD_1LA0RC_1RD1RB_---1LG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17148_06 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE1LD_1LB0LG_0RA0LF_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_1LE1RD_1RB0RG_0LA0RF_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17148_07 : ~halts (TM_from_str "1RB1RF_0LC1RD_0RA0LD_1RE0RG_1LE0LF_1RC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17148_08 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RE1LD_1LE1RG_1RA0LB_---0LG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17148_09 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LC1LD_1LE0LG_1RA0RC_0RE0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010111 d1=010110 d1a=- *)
Lemma sbc7_17148_10 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD0RB_1LA1LB_1RF1LC_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17148_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0RG0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17148_12 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RA0LD_1LB1RE_0RF0LE_1LC0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_17148_13 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RD0LD_1LA0LF_1RF1RE_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17148_14 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RE0RD_1LB---_0LF0RA_0LG0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
