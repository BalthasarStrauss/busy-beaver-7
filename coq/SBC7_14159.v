(* SBC7_14159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14159_00 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD1RF_1LE1LG_1RA0RB_0RD1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14159_01 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1RE0RG_1LF1LA_---1LB_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1LE0LG_1RF1RA_---1RB_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [0] [1] [1] [1] [0;0;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14159_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_0LD1RF_1RE0LB_1LA---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14159_03 : ~halts (TM_from_str "1RB0LF_0RC0LD_0LD1RF_1RE0LD_1LA---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14159_04 : ~halts (TM_from_str "1RB0LF_0RC0LD_0LD1RF_1RE0RB_1LA---_0RG0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14159_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD0LC_1RE0LB_1LA1RC_1LE1LG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14159_06 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD0RA_1LE0LA_0LF---_1LG1LB_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD0LA_1RE0RA_0RF---_1RG1RB_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14159_07 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA---_0LE1LD_1RE1RF_1RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14159_08 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD---_0LE1LD_1RE1RF_1RB0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14159_09 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LD_1RE0LA_0RB1LA_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RD_1LE0RA_0LB1RA_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14159_10 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0LD_1RE0LA_0RB1LA_1LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0RD_1LE0RA_0LB1RA_1RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14159_11 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD0RA_1LE1RA_---1LA_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD0LA_1RE1LA_---1RA_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14159_12 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1RC_1LG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1LC_1RG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14159_13 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1RC_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1LC_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14159_14 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LA_0LE0RA_1RB1RF_0LG---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RA_0RE0LA_1LB1LF_0RG---_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
