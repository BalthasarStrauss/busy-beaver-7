(* BSIM7_10294.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=423342752188023 ops=43932715 p=12 *)
Lemma bsim_10294_00 : halts (TM_from_str "1RB0LG_1RC0RE_1LD1RF_1RB1LD_1RF0LE_0RA1RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43932731). vm_cast_no_check (eq_refl (Some true)). Qed.
