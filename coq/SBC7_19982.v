(* SBC7_19982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19982_00 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_1RF0LD_1LB0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_1LF0RD_1RB0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19982_01 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LE0RD_0RC1RE_1RF0LA_0RB0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19982_02 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LF1LD_1LA0RF_---1RD_1RC1RB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RF1RD_1RA0LF_---1LD_1LC1LB_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19982_03 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RA0LD_1LA0LC_0LF0RE_0LG---_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LA0RD_1RA0RC_0RF0LE_0RG---_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19982_04 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RA0LD_1LA0LC_0LF0RE_0LG---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LA0RD_1RA0RC_0RF0LE_0RG---_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19982_05 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RA0LD_1LA1RF_---1RD_0RA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LA0RD_1RA1LF_---1LD_0LA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19982_06 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0LD_1LA1RF_---1RD_0RA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0RD_1RA1LF_---1LD_0LA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19982_07 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RF0LD_1LA1RF_---1RD_0RA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_1LF0RD_1RA1LF_---1LD_0LA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19982_08 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LG0LD_0RE---_0LF0RG_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1RG0RD_0LE---_0RF0LG_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19982_09 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RE1LD_1RE0LF_1LB0RF_0LA0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RF_1LE1RD_1LE0RF_1RB0LF_0RA0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19982_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LD0LD_1LA1LE_1LB0LF_0RD0LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RD0RD_1RA1RE_1RB0RF_0LD0RC_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19982_11 : ~halts (TM_from_str "1RB1LG_1LC1RB_---1RD_0LA0RE_1LF0RB_1LA0LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_---1LD_0RA0LE_1RF0LB_1RA0RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19982_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA0RD_0LA0LE_1RF0LA_0RB---_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1RA0LD_0RA0RE_1LF0RA_0LB---_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19982_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD0LB_---1RE_1RF0RG_0RA0RE_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19982_14 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RD0LB_---1RE_1RF1RG_0RA0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
