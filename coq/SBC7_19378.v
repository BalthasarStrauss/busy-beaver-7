(* SBC7_19378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_19378_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LE0LD_1LE---_1LF0RF_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RE0RD_1RE---_1RF0LF_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_19378_01 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1RE0LC_1LF---_0RA0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1LE0RC_1RF---_0LA0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_19378_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1RE0LE_1LF---_0RA0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1LE0RE_1RF---_0LA0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_19378_03 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LG0LD_1RE1LE_1LF---_0RA0LE_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RG0RD_1LE1RE_1RF---_0LA0RE_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19378_04 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RF0LD_0LE0LB_1RC0LC_1RB---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19378_05 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RF0LD_0LE0LB_1RC0LC_1RB---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19378_06 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1LF1LE_1LD0LD_1LA1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD1LC_1RF1RE_1RD0RD_1RA1LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19378_07 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RC_1RA1LE_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD1LC_1LA1RE_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19378_08 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF0LD_0RE---_0RA1LC_0LC0LG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1LF0RD_0LE---_0LA1RC_0RC0RG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19378_09 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LE0RD_1RG0RB_0LF---_1LG0LE_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RE0LD_1LG0LB_0RF---_1RG0RE_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19378_10 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RB0RD_0RF1RE_1LB0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LB0LD_0LF1LE_1RB0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19378_11 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RB0RD_0RF1RE_1LE0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LB0LD_0LF1LE_1RE0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19378_12 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RB0RD_0RF1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LB0LD_0LF1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_19378_13 : ~halts (TM_from_str "1RB1LB_1LC1LE_0RG0LD_1LA1LB_1RE0RF_---1RC_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RE_0LG0RD_1RA1RB_1LE0LF_---1LC_0LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19378_14 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD0RA_1RF1RE_0RG0RD_0LA---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
