(* SBC7_19210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19210_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LA0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19210_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RD_0LE0LF_1RB1LC_0RE0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE0RD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19210_02 : ~halts (TM_from_str "1RB0RG_0RC1RB_0LD1RA_0RE1LF_1LF0RA_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19210_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RG_0LE---_1LB1LF_0RG1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_19210_04 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_1RC0LA_1LC1LF_1RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1RE_1LC0RA_1RC1RF_1LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_19210_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LE_1RC0RG_1LC1LF_0LD0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1RE_1LC0LG_1RC1RF_0RD0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19210_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_1RD0LE_1LC0RA_0LF---_1LD1LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1LD0RE_1RC0LA_0RF---_1RD1RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19210_07 : ~halts (TM_from_str "1RB0RG_0RC1RC_0LD1RA_0RE1LF_1LF0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19210_08 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD1RE_0LE0RA_1RF0LF_0RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19210_09 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0RA_0LE0LE_0LF1LE_1RA1RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19210_10 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0RA_0LE0LE_0LF1LE_1RF1RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19210_11 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19210_12 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0RB_1RE0LF_0LD---_1LA1LG_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19210_13 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD---_1RE0RA_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19210_14 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
