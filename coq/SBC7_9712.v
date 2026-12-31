(* SBC7_9712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_00 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LE1RD_1RE0LF_1LD0RA_0RC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_9712_02 : ~halts (TM_from_str "1RB1LF_0LC0RG_0LF0RD_1LE0LC_1RA0LD_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0RF0LD_1RE0RC_1LA0RD_0LA0RE_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9712_03 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RC1RD_0RE0LA_1LF1RA_0LA1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9712_04 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RC1RD_0RE0LD_1LF1RA_0LA1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9712_05 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RD1RC_1LE1RA_0LA0LB_0LA0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_06 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RD1RC_1LE1RB_0LA0RE_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0LD1LC_1RE1LB_0RA0LE_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_07 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0LD_0RB1LA_1LF---_1RC0RD_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_08 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0LD_0RB1LA_1LF---_1RC0RD_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_09 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0LD_0RB1LA_1LF---_1RC0RD_1RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_10 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0LD_0RB1LA_1LF---_1RC0RD_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9712_11 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE0LD_1RE---_1LA1RE_1LB0LA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0LE0RD_1LE---_1RA1LE_1RB0RA_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9712_12 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RE1RD_0RE0LB_1LF1RA_0LA0RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9712_13 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RF0LD_1LE---_1RA0LB_1LD1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_0LF0RD_1RE---_1LA0RB_1RD1LG_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9712_14 : ~halts (TM_from_str "1RB1LF_0LC0RG_0RF1RD_0RE1LA_1LF1RC_0LA0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
