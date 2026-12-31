(* SBC7_19040.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19040) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19040_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LC_0LB0LE_0RF---_1LA1RD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19040_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LC_0LB0LE_0RF---_1LA1RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19040_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD1LD_1LE1RF_0LB0LD_0LG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD1RD_1RE1LF_0RB0RD_0RG---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19040_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RF1LD_1LE---_0LB0LF_1LE1LA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LF1RD_1RE---_0RB0RF_1RE1RA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19040_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RF1LD_1LE---_0LB0LF_1LE1LA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LF1RD_1RE---_0RB0RF_1RE1RA_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19040_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RF1LD_1LE---_0LB0LF_1LE1LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LF1RD_1RE---_0RB0RF_1RE1RA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_19040_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_0LE1RC_1RF0LA_0RA0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_0RE1LC_1LF0RA_0LA0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_19040_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1LE---_1LF0RF_0LG1RC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_1RE---_1RF0LF_0RG1LC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19040_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19040_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19040_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA1LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA1RF_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19040_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA1LF_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA1RF_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19040_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19040_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF0LD_0LE0LB_0RB0RC_1LA---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19040_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LF0LD_0LE0LB_0RB0RD_1LA---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
