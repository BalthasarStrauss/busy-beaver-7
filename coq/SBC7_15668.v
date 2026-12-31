(* SBC7_15668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15668_00 : ~halts (TM_from_str "1RB1LD_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15668_01 : ~halts (TM_from_str "1RB1LD_0LC---_0LG1RD_1LE1LB_1RE0RF_1LG0RD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RG1LD_1RE1RB_1LE0LF_1RG0LD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15668_02 : ~halts (TM_from_str "1RB1LD_0LC---_0LG1RD_1LE1LB_1RE0RF_1LG0RD_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RG1LD_1RE1RB_1LE0LF_1RG0LD_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15668_03 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1LD_1RE0LF_1RA1RC_1LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15668_04 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1RC_0LE0RG_0RF1LE_1LG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LD1LC_0RE0LG_0LF1RE_1RG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15668_05 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1RC_0LE1RE_0RF0LG_1LG0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LD1LC_0RE1LE_0LF0RG_1RG0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15668_06 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1RC_0LE1RE_0RF0LG_1LG1RB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LD1LC_0RE1LE_0LF0RG_1RG1LB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15668_07 : ~halts (TM_from_str "1RB1LD_0LC---_1LE0RD_1RE0LG_1LF0RA_1LD0RG_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_1RE0LD_1LE0RG_1RF0LA_1RD0LG_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15668_08 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0RD_1RE0LF_1LF0RA_0LG1LC_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_1RG0LD_1LE0RF_1RF0LA_0RG1RC_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15668_09 : ~halts (TM_from_str "1RB1LD_0LC---_1LG0RD_1RE0LF_1LF0RA_0LG1LC_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_1RG0LD_1LE0RF_1RF0LA_0RG1RC_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15668_10 : ~halts (TM_from_str "1RB1LD_0LC---_1RA0LD_1LE1LG_0RF0LA_1RG1RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_15668_11 : ~halts (TM_from_str "1RB1LD_0LC---_1RE0LD_1LC1LF_1RF1RC_0RA0RG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15668_12 : ~halts (TM_from_str "1RB1LD_0LC---_1RE1LD_0LE1LB_0RF0LG_1LB1RE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_1LE1RD_0RE1RB_0LF0RG_1RB1LE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15668_13 : ~halts (TM_from_str "1RB1LD_0LC---_1RG1LD_1LE0LC_1RE1RF_0RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15668_14 : ~halts (TM_from_str "1RB1LD_0LC0LA_---1LD_1LE0LG_1RF0LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0RA_---1RD_1RE0RG_1LF0RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
