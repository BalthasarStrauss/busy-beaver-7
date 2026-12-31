(* SBC7_20058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_00 : ~halts (TM_from_str "1RB1RB_1LC1RE_1RE0LD_1LE---_1LF0LG_1LG0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1LE0RD_1RE---_1RF0RG_1RG0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20058_01 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LG0RD_0LE0LE_1LA0LC_0RB1LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0RG0LD_0RE0RE_1RA0RC_0LB1RD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_02 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LG0RD_0LE0LE_1LA0LC_0RB1RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0RG0LD_0RE0RE_1RA0RC_0LB1LC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LG0RD_0LE1LD_1LA0LC_0RB0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0RG0LD_0RE1RD_1RA0RC_0LB0RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LG0RD_0LE1LD_1LA0LC_0RB1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0RG0LD_0RE1RD_1RA0RC_0LB1RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LG0RD_0LE1LD_1LA0LC_0RB1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0RG0LD_0RE1RD_1RA0RC_0LB1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20058_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RD0LD_0LE0LC_1LA1LG_0RA0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LD0RD_0RE0RC_1RA1RG_0LA0LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20058_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LD0LC_1RE0LB_0LA0RB_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1RD0RC_1LE0RB_0RA0LB_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_20058_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB1LG_1LF0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20058_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_0LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20058_10 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_0LB1LF_1RG0RA_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20058_11 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_0LB1LF_1RG0RA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20058_12 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0LE_1LE1LB_0LF0RB_0LA1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_0LD0RE_1RE1RB_0RF0LB_0RA1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20058_13 : ~halts (TM_from_str "1RB1RB_1RC---_0RD0LE_1LE1RC_0LF0RB_0LA1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_0LD0RE_1RE1LC_0RF0LB_0RA1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20058_14 : ~halts (TM_from_str "1RB1RB_1RC---_1LD0RF_0LA0LE_0RA1LF_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC---_1RD0LF_0RA0RE_0LA1RF_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
