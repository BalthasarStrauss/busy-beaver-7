(* SBC7_13785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13785_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD1RA_1LE0RA_1LB0LG_0RF0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13785_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD1RA_1LE0RA_1LB0LG_1RA0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13785_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA---_1LA1LE_0RA1RG_1RE1RF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13785_03 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LF_1RE0LE_1RC0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13785_04 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0LF_1RE0LE_1RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13785_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_0RA0LE_1LF---_0LA0LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LA_0LA0RE_1RF---_0RA0RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13785_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_0RA0LE_1LF---_0LA0LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LA_0LA0RE_1RF---_0RA0RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13785_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RA_1LG0LE_1LA---_0RF0RB_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13785_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LE1LE_1LB0LG_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RE1RE_1RB0RG_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13785_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LE1LE_1LB0LG_0LC1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RE1RE_1RB0RG_0RC1LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13785_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LF1LE_1RE0RB_0LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RF1RE_1LE0LB_0RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13785_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA1RG_1LE1RE_0RB1LG_0LA---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA1LG_1RE1LE_0LB1RG_0RA---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13785_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RA_1LA1RE_0RB1LA_0LA1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13785_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13785_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RC_0LA1RE_1LB0RB_1RF0RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.
