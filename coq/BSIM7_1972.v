(* BSIM7_1972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93220351616039 ops=28437092 p=12 *)
Lemma bsim_1972_00 : halts (TM_from_str "1RB1RF_0RC1RA_1RD0RE_1RE0RA_0LA0LE_1LE0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28437108). vm_cast_no_check (eq_refl (Some true)). Qed.
