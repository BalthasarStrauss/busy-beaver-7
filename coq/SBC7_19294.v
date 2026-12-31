(* SBC7_19294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19294_00 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19294_01 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19294_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD1RF_0LA0RB_0LC0RG_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19294_03 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1LE_1LE0LG_1LA1LC_1LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD1RE_1RE0RG_1RA1RC_1RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B C [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19294_04 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1LE_1LE0LG_1RA1LC_1LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD1RE_1RE0RG_1LA1RC_1RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B C [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_19294_05 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1LE_1RE0LG_1LA1LC_1LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD1RE_1LE0RG_1RA1RC_1RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B C [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19294_06 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1LE_1RE0LG_1RA1LC_1LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD1RE_1LE0RG_1LA1RC_1RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F E D [0] [1] [1;0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19294_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD1RE_0LE1LG_1RB0LB_0LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19294_08 : ~halts (TM_from_str "1RB1LA_0RC0RG_0LD0RA_1LE---_0LF1LE_1LB0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_0RD0LA_1RE---_0RF1RE_1RB0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19294_09 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LC0LD_1RB0LE_0LF1RC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RC0RD_1LB0RE_0RF1LC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19294_10 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LC0LD_1RB0LE_1LF1RC_1LD1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RC0RD_1LB0RE_1RF1LC_1RD1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19294_11 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LC0LD_1RB0LE_1LF1RC_1LD1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RC0RD_1LB0RE_1RF1LC_1RD1LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19294_12 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RA_0LE1LG_0LF0LD_1LB---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LA_0RE1RG_0RF0RD_1RB---_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19294_13 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD1RA_0LE1LG_0LF0LD_1RA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD1LA_0RE1RG_0RF0RD_1LA---_0RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19294_14 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LA---_0RF0LE_1RF1LA_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
