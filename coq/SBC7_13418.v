(* SBC7_13418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13418_00 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RD_0LE1RG_0LF1LE_1RC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13418_01 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RD_0LE1RG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13418_02 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RF_0LE1RG_0LF1LE_1RC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13418_03 : ~halts (TM_from_str "1RB0LC_0RC0LA_0LD0RG_1RE0LE_0RF0LG_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13418_04 : ~halts (TM_from_str "1RB0LC_0RC0LA_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13418_05 : ~halts (TM_from_str "1RB0LC_0RC0LA_0RD0RE_1LE1RF_0LF---_1RC1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13418_06 : ~halts (TM_from_str "1RB0LC_0RC0LB_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13418_07 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RA_0LE1RA_1LF0LE_0LG---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LA_0RE1LA_1RF0RE_0RG---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13418_08 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD0RF_1LE---_0LA0LB_0RE0RG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RC_1RD0LF_1RE---_0RA0RB_0LE0LG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13418_09 : ~halts (TM_from_str "1RB0LC_0RC0LC_1LD1RE_0LE0RA_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13418_10 : ~halts (TM_from_str "1RB0LC_0RC0LD_0LD0RG_1LE1LG_1LF0RE_1LA---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_0RD0LG_1RE1RG_1RF0LE_1RA---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13418_11 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LA1LF_0LG1RE_1RC---_0LB0RF_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RA1RF_0RG1LE_1LC---_0RB0LF_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13418_12 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LA1RD_0LF1RE_1RC---_0LE1LG_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RA1LD_0RF1LE_1LC---_0RE1RG_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13418_13 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LA1RD_0LF1RE_1RC---_0LE1LG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RA1LD_0RF1LE_1LC---_0RE1RG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13418_14 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD0LG_0LE0RE_1RF1LC_0RC1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RD_1RD0RG_0RE0LE_1LF1RC_0LC1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
