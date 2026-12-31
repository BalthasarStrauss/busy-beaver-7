(* BSIM7_15894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31052232627974 ops=26579687 p=12 *)
Lemma bsim_15894_00 : halts (TM_from_str "1RB---_0RC1RB_1RD1RG_1LE0LD_1RF0LD_1RB0RE_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26579703). vm_cast_no_check (eq_refl (Some true)). Qed.
