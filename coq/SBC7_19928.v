(* SBC7_19928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19928_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1LA1LD_0RE1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1RA1RD_0LE1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19928_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LD_1LA1LD_0RE1RB_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RD_1RA1RD_0LE1LB_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19928_02 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LE_0RC0RC_0LA0RB_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RE_0LC0LC_0RA0LB_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19928_03 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RD_1LA1LD_0RE1RB_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1LD_1RA1RD_0LE1LB_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19928_04 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD0LD_1LE0RE_0LA0LD_---1LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19928_05 : ~halts (TM_from_str "1RB1LF_1RC0RF_0RD1RC_1LE0RE_0LA0LD_---1LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19928_06 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0LF_1LE0LD_0LA0RE_0LB1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD0RF_1RE0RD_0RA0LE_0RB1LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19928_07 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD0RD_1RA0LE_1LD0LE_0RG0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19928_08 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD0LE_0LC---_1RF1LC_1LG1RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19928_09 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD1LE_1LE---_1LG0LA_1RB0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD1RE_1RE---_1RG0RA_1LB0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19928_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RA_1LE1RD_0RD0LA_0RF0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19928_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RA_1LE1RD_1RB0LA_0RF0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19928_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RA_0LE---_1LA1LE_0LE1LB_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LA_0RE---_1RA1RE_0RE1RB_0LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19928_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0RA_0LE---_1LA1LE_0LE1LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0LA_0RE---_1RA1RE_0RE1RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19928_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1LD_1RE0LF_1LC0RA_1LD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
