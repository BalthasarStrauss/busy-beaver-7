(* SBC7_14387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14387_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14387_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LG0LD_1RE---_1RF0RC_0LF1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RG0RD_1LE---_1LF0LC_0RF1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14387_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LG1RB_1RE---_1RF0RC_0LF1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RG1LB_1LE---_1LF0LC_0RF1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14387_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RA1LE_0RE1LF_0RA---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14387_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RA0LD_1RA1RE_0LF---_0RA1LF_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14387_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE0LD_1RE1LF_0RF0LB_0LA1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE0RD_1LE1RF_0LF0RB_0RA1RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14387_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE1LA_0RB1RE_0LE0RF_1RA---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14387_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_0RE---_0LC1RG_1LA0RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14387_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA0LE_1LC1LG_1LG1RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14387_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA0LE_1LC1RF_1LD0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14387_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA0LE_1LC1RF_1LD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14387_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RE0LB_1RB0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14387_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA0LB_1RF1RA_0LE0RA_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14387_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1RA1LA_1RF1LF_1RD0RA_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_14387_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA---_1RF1RG_0RB1RF_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.
