(* SBC7_14547.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14547) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_05 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB1LG_0RA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB1RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LG_1LB1RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1RG_1LB---_0RG0RE_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14547_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1RD_0LE---_1RC1LF_0LG0RG_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14547_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RF0LD_0LE---_1RF1LB_1LG1LA_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0LF0RD_0RE---_1LF1RB_1RG1RA_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14547_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RF0LD_0LE1RG_1RF1LB_1LD1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_0LF0RD_0RE1LG_1LF1RB_1RD1RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14547_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LA1LD_1LE0LC_1RA0LG_1RE---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RA1RD_1RE0RC_1LA0RG_1LE---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14547_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1LD_1LE0LC_1RA0LD_1RE---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1RD_1RE0RC_1LA0RD_1LE---_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14547_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LG1RD_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LF_1RG1LD_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
