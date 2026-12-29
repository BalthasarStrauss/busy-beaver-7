(* BSIM7_1682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34178675353927994 ops=933776001 p=12 *)
Lemma bsim_1682_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 933776017). vm_cast_no_check (eq_refl (Some true)). Qed.
