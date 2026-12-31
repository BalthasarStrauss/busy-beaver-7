(* SBC7_14630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14630_00 : ~halts (TM_from_str "1RB0RC_0RC0RD_0LD1LC_1LE1RG_1LA0LF_1LA---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_0RD1RC_1RE1LG_1RA0RF_1RA---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14630_01 : ~halts (TM_from_str "1RB0RC_0RC0RD_0RD0LD_1LE1RF_1LA0LG_0RE1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14630_02 : ~halts (TM_from_str "1RB0RC_0RC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14630_03 : ~halts (TM_from_str "1RB0RC_0RC0RD_0RD0LD_1LE1RF_1LA0RC_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14630_04 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD0LC_1LE0RE_1LA0RF_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD0RC_1RE0LE_1RA0LF_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14630_05 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD1RB_0LE0RA_1LF0LE_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD1LB_0RE0LA_1RF0RE_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=00110 d1=01110 d1a=01 *)
Lemma sbc7_14630_06 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD1RB_0LE0RA_1LG0RF_0LD---_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD1LB_0RE0LA_1RG0LF_0RD---_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;0;1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14630_07 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD1RB_0LE1RF_1LF0LE_1LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LD_1RD1LB_0RE1LF_1RF0RE_1RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14630_08 : ~halts (TM_from_str "1RB0RC_0RC0RD_1RD1LF_0RE0LG_1LF1RA_0LC1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_14630_09 : ~halts (TM_from_str "1RB0RC_0RC0RE_0LD0LF_1LE---_1RA1LA_1LG0LB_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LE_0RD0RF_1RE---_1LA1RA_1RG0RB_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14630_10 : ~halts (TM_from_str "1RB0RC_0RC0RE_0RD---_0RE1LG_0LF1RA_0LG1LD_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_14630_11 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RG_0LE---_0LA1LF_1LA0LD_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD1LG_0RE---_0RA1RF_1RA0RD_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [1] [0] [0;0;1] [0] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14630_12 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1LC_0LE0RA_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1RC_0RE0LA_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14630_13 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1LC_0LE0RF_1LA1LE_1RB0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD1RC_0RE0LF_1RA1RE_1LB0LG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14630_14 : ~halts (TM_from_str "1RB0RC_0RC0RF_0RD1RB_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0LD1LB_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
