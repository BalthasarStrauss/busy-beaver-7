(* RRBA7_3618.v — 1 machine-checked BB(7) RRBA proofs (shard 3618) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3618_00 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RD0LC_1LA1RF_1LF1LC_0RD0RG_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
