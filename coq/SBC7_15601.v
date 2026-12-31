(* SBC7_15601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_15601_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RE0RB_1RF0LE_1RG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15601_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_0RA1RF_1LF0LD_1RE1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_0LA1LF_1RF0RD_1LE1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15601_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_0RB0LF_1LF0RE_0LG1RB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_0LB0RF_1RF0LE_0RG1LB_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15601_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1RE0LF_1LF0RE_0LG1RB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_1LE0RF_1RF0LE_0RG1LB_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15601_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1RE1LF_1LD0LG_1LB0LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_1LE1RF_1RD0RG_1RB0RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15601_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_1RE1LF_1LD0LG_1LB0RA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_1LE1RF_1RD0RG_1RB0LA_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15601_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LB_1LA1LF_1RF1RE_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RB_1RA1RF_1LF1LE_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15601_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LB_1LA1LG_0RF1RE_0LA1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RB_1RA1RG_0LF1LE_0RA1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15601_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LF_1RA0RA_0RD1RF_1LG---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15601_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LA---_1RF1LA_1LF1LB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RA---_1LF1RA_1RF1RB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15601_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LA0LB_1RF1LA_0RC1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RA0RB_1LF1RA_0LC1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15601_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1LE---_1RF1LA_1LF1LB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1RE---_1LF1RA_1RF1RB_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15601_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0RG_1LE0LB_1LF1LB_1RA---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0LG_1RE0RB_1RF1RB_1LA---_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15601_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1LE_1RA0RC_1RD0LF_1LG0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15601_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA0RF_0RD1RB_1LC---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
