(* SBC7_19026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LG1RD_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LG1RD_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE1LG_0RF1LB_0LA1RD_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE1LG_0RF1LB_1LG1RD_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19026_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19026_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19026_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE---_0LB0LG_1RG1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE---_0RB0RG_1LG1LA_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_0LG0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_0RG0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_0LG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_0RG1LA_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_1LG0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_1RG0LF_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_1LG1RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_1RG1LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19026_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LF1LD_0LE0RE_0LB1RB_1LG1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RF1RD_0RE0LE_0RB1LB_1RG1LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
