(* SBC7_7086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_0RE0LF_0LB1LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_0LE0RF_0RB1RG_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_0RE0LF_0LB1LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_0LE0RF_0RB1RG_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_02 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_0RE0LF_0LB1LG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_0LE0RF_0RB1RG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_03 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_0RG0LF_0LB1LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_0LG0RF_0RB1RG_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_04 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7086_10 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1RG0LF_0LB1LE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1LG0RF_0RB1RE_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_7086_11 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RE1LD_0LE---_1LB1RF_0LA0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LE1RD_0RE---_1RB1LF_0RA0LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010101 d1=001101 d1a=- *)
Lemma sbc7_7086_12 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RF0LD_0LE---_1LA1LC_0RG0RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7086_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_---1LD_0LE0RG_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_---1RD_0RE0LG_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7086_14 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE0LD_0LE0LG_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RE0RD_0RE0RG_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
