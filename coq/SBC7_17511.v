(* SBC7_17511.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17511) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_00 : ~halts (TM_from_str "1RB---_1LC0LA_0LF0RD_0LA1RE_0RB0LC_1LD1LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RF0LD_0RA1LE_0LB0RC_1RD1RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_01 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0RD_0LF1LE_0RC0LD_1RE1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1RD0LD_0RF1RE_0LC0RD_1LE1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17511_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE0LF_1LA0RC_1LB1RG_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE0RF_1RA0LC_1RB1LG_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17511_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RG1LD_0LE0LG_1LF0RC_1LA1RE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LG1RD_0RE0RG_1RF0LC_1RA1LE_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_04 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1LF0RE_1RD0LA_0RD0LG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1RF0LE_1LD0RA_0LD0RG_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17511_05 : ~halts (TM_from_str "1RB---_1LC0LC_0RC1LD_0LE0LB_1LF0RG_0RG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LC1RD_0RE0RB_1RF0LG_0LG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17511_06 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1LB_1LE0RG_0LF1RE_1RC1RB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1RB_1RE0LG_0RF1LE_1LC1LB_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17511_07 : ~halts (TM_from_str "1RB---_1LC0LC_1LF1LD_0LE0LB_1LF0RG_0RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RF1RD_0RE0RB_1RF0LG_0LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_08 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_0RC0LG_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_0LC0RG_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_09 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RD_0LF1RE_1LF1RB_0RC0LG_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LD_0RF1LE_1RF1LB_0LC0RG_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17511_10 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1RD_0LB1LB_1LF0RC_1RB1LD_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LG1LD_0RB1RB_1RF0LC_1LB1RD_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17511_11 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0RD_0RE1RD_1LF1LB_1LG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LD0LD_0LE1LD_1RF1RB_1RG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17511_12 : ~halts (TM_from_str "1RB---_1LC0LF_0RG1LD_1LE1LA_0RF0LC_1RB1RC_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG1RD_1RE1RA_0LF0RC_1LB1LC_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LE0RA_1LF0LG_1LA1RC_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RE0LA_1RF0RG_1RA1LC_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17511_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_0LA1RE_1LF0RG_0RD1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_0RA1LE_1RF0LG_0LD1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
