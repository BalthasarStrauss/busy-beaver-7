(* SBC7_19032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LF0LD_1RA0LE_0LF0RG_0RA1RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LG0LD_1RA0LE_0LF0RB_0RA1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LG0LD_1RA0LE_0LF0RB_0RA1RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LG0LD_1RA0LE_0LF0RC_0RA1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LG0LD_1RA0LE_0LF1RC_0RA1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19032_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB0LG_0RF0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19032_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19032_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB0RE_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19032_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB0RG_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19032_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB1LG_0RF0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19032_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA0LD_1RE1LF_1RB1RG_0RF0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19032_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RB0LD_1RA0LE_0LF1RG_0RC1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19032_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE0LD_1RE1LF_1RB1LG_0RF0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19032_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RE0LD_1RE1LF_1RB1RG_0RF0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19032_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LE0LD_1LA0RC_1RB1LF_1LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_0RE0RD_1RA0LC_1LB1RF_1RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
