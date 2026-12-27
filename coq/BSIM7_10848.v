(* BSIM7_10848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=846731369403146 ops=45599756 p=9 *)
Lemma bsim_10848_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA0LE_1RB1RF_---0LD_1RG0LF_0RD1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45599772). vm_cast_no_check (eq_refl (Some true)). Qed.
