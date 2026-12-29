(* SBC7_6266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6266_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LA_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RA_1LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LD_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RD_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6266_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RD_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LD_1RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RD_1LG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---1LA_1RG1LA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---1RA_1LG1RA_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6266_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---1LA_1RG1LA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---1RA_1LG1RA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6266_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE1LG_0RF1LE_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6266_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE1LG_0RF1RA_1RC1LD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6266_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0RE1LG_0RF1RA_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6266_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_1LE0RF_1LF0LG_1RB0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RD_1RE0LF_1RF0RG_1LB0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6266_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_1LE1LG_1RA1LA_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6266_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_1RE1LE_1LB1LG_1RC1RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6266_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_1RE1LG_1LB1LA_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
