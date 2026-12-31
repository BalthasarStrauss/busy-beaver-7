(* SBC7_19494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_1LG0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_1RG0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_1RG0LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_1LG0RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LF0LF_1RG0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RF0RF_1LG0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG0LF_---0LC_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG0RF_---0RC_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LE_1RB1RD_1LG0LF_---0LC_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB1RE_1LB1LD_1RG0RF_---0RC_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19494_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RB_1LA0LF_0LG0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19494_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RB_1LA0LF_0LG0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19494_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RB_1LA0LF_1LG0LE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19494_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RF_1LA0LE_0RG0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19494_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1RE_1RA0RF_1LA0LE_0RG0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1RB1LE_1RB1LF_0LB0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1LB1RE_1LB1RF_0RB0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19494_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD---_1RB1LE_1RB1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD---_1LB1RE_1LB1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19494_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD---_0RB0LF_1LF1LD_0LG1RB_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD---_0LB0RF_1RF1RD_0RG1LB_0LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19494_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19494_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_0LE0LG_0RF0LD_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_0RE0RG_0LF0RD_1RA1LF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
