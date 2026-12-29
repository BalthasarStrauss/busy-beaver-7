(* SBC7_7946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7946_00 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD1RE_0LE1RB_0RG0RF_1LA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7946_01 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD1RE_0LE1RB_0RG1RF_0LA---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7946_02 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD1RF_1RE1RB_1RA1LB_0RG---_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7946_03 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RG_1LE0RG_0LA0LF_1LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD0LG_1RE0LG_0RA0RF_1RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7946_04 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RG_1LE0RG_0LA0LF_1LA---_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD0LG_1RE0LG_0RA0RF_1RA---_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7946_05 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RG_1LE0RG_0LA0LF_1LA---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD0LG_1RE0LG_0RA0RF_1RA---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7946_06 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RA_1LE0RG_0LA0LF_1LA---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LA_1RE0LG_0RA0RF_1RA---_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7946_07 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RA_1LE0RG_0LA0LF_1LA---_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LA_1RE0LG_0RA0RF_1RA---_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7946_08 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RA_1LE0RG_0LA0LF_1LA---_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LA_1RE0LG_0RA0RF_1RA---_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7946_09 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RB_0LE0LG_0LA1LF_1LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LB_0RE0RG_0RA1RF_1RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7946_10 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RB_0LE0LG_0LA1LF_1LA---_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LB_0RE0RG_0RA1RF_1RA---_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7946_11 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RB_0LE0LG_0LA1LF_1LA---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD1LB_0RE0RG_0RA1RF_1RA---_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7946_12 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_0LA1LD_0RF1RB_0RG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7946_13 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD1RE_0LA1LD_0RF1RB_1RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_7946_14 : ~halts (TM_from_str "1RB1LD_0RC0LB_0RD0LE_1LE0RG_0LF---_0LA1LA_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0LD0RE_1RE0LG_0RF---_0RA1RA_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.
