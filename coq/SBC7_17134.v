(* SBC7_17134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17134_00 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB0LG_0RA0LF_0RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB0RG_0LA0RF_0LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_17134_01 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LE_0RA0LG_0LB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RE_0LA0RG_0RB0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17134_02 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LG_0LA1LF_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RG_0RA1RF_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17134_03 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LG_0RA0LF_0RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RG_0LA0RF_0LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17134_04 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LG_0RA0LF_0RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RG_0LA0RF_0LG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17134_05 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB1LG_0RA1LF_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB1RG_0LA1RF_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17134_06 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG0LD_1LE1LG_0RA0LB_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LG0RD_1RE1RG_0LA0RB_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17134_07 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RG0LD_1LE1LG_1LF0LB_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LC_1LG0RD_1RE1RG_1RF0RB_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17134_08 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LA_1RE0LA_1RA0RG_0RD1LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17134_09 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LA_1RE0LA_1RA0RG_1LD1LD_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17134_10 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LA_1RE0LA_1RF0RG_1LD1LD_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17134_11 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LA_1RE1RE_1RA0RG_1LF0LA_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17134_12 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LA_1RE1RE_1RF0RG_1LF0LA_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17134_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_1LE1LB_1RA0RC_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17134_14 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_1LE1LB_1RA0RC_1RG0RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
