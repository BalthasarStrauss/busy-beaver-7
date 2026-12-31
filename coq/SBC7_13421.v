(* SBC7_13421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13421_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RG_1RE1RC_1LB0RG_0LG---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13421_01 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LC1LD_0LE0LG_1LA0RA_---1RA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RC1RD_0RE0RG_1RA0LA_---1LA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13421_02 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_13421_03 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD0RG_1LE0LA_1RB0LB_---1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD0LG_1RE0RA_1LB0RB_---1LC_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13421_04 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1LF_1LE---_0LA0LD_0RG0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1RD1RF_1RE---_0RA0RD_0LG0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13421_05 : ~halts (TM_from_str "1RB0LC_0RC0LF_1LD1RE_0LE0RA_1RB0RF_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13421_06 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD0RG_1LE1LB_0LA0RB_1LD---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_1LD0LG_1RE1RB_0RA0LB_1RD---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_13421_07 : ~halts (TM_from_str "1RB0LC_0RC0LF_1RD1RE_1LC1LG_0RA1LB_0LA0LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13421_08 : ~halts (TM_from_str "1RB0LC_0RC0LG_0LD1RD_0RE0RA_1LF---_1LG0LA_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_0RD1LD_0LE0LA_1RF---_1RG0RA_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13421_09 : ~halts (TM_from_str "1RB0LC_0RC0LG_0LD1RD_0RE0RA_1LF---_1LG0RC_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_0RD1LD_0LE0LA_1RF---_1RG0LC_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_13421_10 : ~halts (TM_from_str "1RB0LC_0RC0LG_0RD0RA_1RE1RC_0RF0LE_1LG---_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13421_11 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RB_0LE0LB_1RF1LC_0LC1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LB_0RE0RB_1LF1RC_0RC1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13421_12 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LE---_1RF0LB_0RC0RF_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13421_13 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RE_0LE0RA_1RB0RF_0LC---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13421_14 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD1LA_1RE0RB_1LC1LF_0LB0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD1RA_1LE0LB_1RC1RF_0RB0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
